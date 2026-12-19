#!/usr/bin/env bash
# Optional spill space for a single disposable GitHub-hosted Linux job.
# Source from the build step. This is never needed to reproduce the checks.
if [[ ${GITHUB_ACTIONS:-} != true || ${RUNNER_ENVIRONMENT:-} != github-hosted ||
      ${RUNNER_OS:-} != Linux || ${GITHUB_REPOSITORY:-} != samyakj5/erdos-272 ||
      ${GITHUB_REF:-} != refs/heads/main || ${GITHUB_EVENT_NAME:-} != workflow_dispatch ]]; then
  echo "Skipping GitHub runner setup."
  return 0
fi
coverage_release_spill() {
  if [[ $coverage_active == yes ]]; then
    sudo -n /sbin/swapoff -- "$coverage_spill" || return 0
  fi
  rm -f -- "$coverage_spill"
}
if [[ $(df --output=avail -k "$RUNNER_TEMP" | tail -1) -gt 50331648 &&
      $(awk '/^SwapTotal:/ {print $2}' /proc/meminfo) -lt 16777216 ]]; then
  coverage_spill=$(mktemp "$RUNNER_TEMP/lean-spill.XXXXXXXX")
  coverage_active=no
  trap coverage_release_spill EXIT
  if fallocate -l 16G "$coverage_spill" && /sbin/mkswap "$coverage_spill" &&
      sudo -n /sbin/swapon -- "$coverage_spill"; then
    coverage_active=yes
  else
    echo "Keeping the runner's default swap space."
  fi
fi
free -m
