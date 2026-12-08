#!/bin/sh
set -eu

packet=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
case "${1:-}" in
    matrix) project=algebra; checks=matrix ;;
    scalar) project=algebra; checks=scalar ;;
    dzq) project=dzq; checks=focused ;;
    *) echo 'Usage: run.sh matrix|scalar|dzq preview|submit RESULT' >&2; exit 2 ;;
esac
if [ "$#" -ne 3 ]; then
    echo 'Usage: run.sh matrix|scalar|dzq preview|submit RESULT' >&2
    exit 2
fi
operation=$2
result=$3
environment=${ODPROOF_ENVIRONMENT:-mathlib-preparations/e0bd0089e793424cbd7f3d0d24b7342c@aae22b4782e2ffe13689e9b57e8772caae150a7022c4394ce23fec09960682d4}
set -- verify "$packet/$project/project" "$result" \
    --focused-checks "$packet/$project/$checks.json" \
    --modal --modal-app "${ODPROOF_MODAL_APP:?Set the approved Modal app}" \
    --modal-image "${ODPROOF_MODAL_IMAGE:?Set the approved Modal image}" \
    --modal-volume "${ODPROOF_MODAL_VOLUME:?Set the approved Modal volume}" \
    --modal-environment "$environment" \
    --allocation-profile "${ODPROOF_ALLOCATION:?Set the approved allocation path}"
case "$operation" in
    preview) set -- "$@" --check-only ;;
    submit)
        set -- "$@" --progress-json \
            --reviewed-preview "${ODPROOF_PREVIEW:?Set the reviewed preview path}" \
            --campaign-budget "${ODPROOF_BUDGET:?Set the approved campaign budget path}"
        ;;
    *) echo 'Select preview or submit.' >&2; exit 2 ;;
esac
exec "${ODPROOF_CLI:?Set the authenticated controller executable}" "$@"
